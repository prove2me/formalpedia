-- Prove2me | Theorems.hex_7c.hex_00.Thm_section5_embed_reversible_clean_permutation
-- name    : section5_embed_reversible_clean_permutation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:36:48.172384+00:00
-- url     : https://prove2.me/theorems/7c0087f2-bde8-4943-a3bd-c5cce2954840
-- title:
--   Embedding a clean reversible basis transformation
-- statement:
--   Let $L$ be a layered circuit on $d+a$ wires that is realizable over NOT/CNOT/Toffoli gates with at most $|L|$ gates and implements a basis transformation $f:\{0,1\}^d\to\{0,1\}^d$ with $a$ clean ancillas. Embed its data and ancilla wires disjointly into an $m$-wire register by $e$ and $h$. Then a NOT/CNOT/Toffoli circuit $C$ exists with
--
--   $$|C|\le|L|,\qquad U_C|z\rangle=|z[e\leftarrow f(z\circ e)]\rangle\quad\text{whenever }z\circ h=0^a.$$
--
--   Here the bracket updates only the embedded data wires. This transports a clean arithmetic implementation into an arbitrary surrounding register.
-- source:
--   Original embedding adapter in Solutions/Section5EmbeddedClassicalArithmetic.lean, lines 10–24, supporting Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5. The reused clean-arithmetic embedding foundation is credited to Robin Kothari, accepted submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), in Solutions/Section5LcgArithmeticFoundation.lean.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_2b.hex_b1.Def_Section5Verified_Section5ClassicalArithmeticRealization
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54

theorem section5_embed_reversible_clean_permutation {main anc m : ℕ}
    (lc : LayeredCircuit (main+anc)) (f : Qubits main → Qubits main)
    (hrev : section5_RevRealizable lc) (hlc : lc.ImplementsOnClean (permMat f))
    (eMain : Fin main ↪ Fin m) (eAnc : Fin anc ↪ Fin m)
    (hdisj : ∀ i j, eMain i ≠ eAnc j) :
    ∃ c : Circuit gatesRev m, c.size ≤ lc.size ∧
      ∀ z : Qubits m, (∀ j, z (eAnc j)=false) →
        act c.unitary (ket z)=ket (updateOn eMain z (f (z ∘ eMain))) := by sorry
