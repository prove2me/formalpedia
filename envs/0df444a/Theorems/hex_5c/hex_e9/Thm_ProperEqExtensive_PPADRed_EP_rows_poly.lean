-- Prove2me | Theorems.hex_5c.hex_e9.Thm_ProperEqExtensive_PPADRed_EP_rows_poly
-- name    : ProperEqExtensive.PPADRed.EP.rows_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:31:04.054457+00:00
-- url     : https://prove2.me/theorems/5ce97425-13b6-5ff5-b0e5-97e31cc9c5e8
-- title:
--   The extraction LP rows are computable in polynomial time
-- statement:
--   Polynomial-time construction of the extraction LP.
--
--   There is a function $R$, computable in polynomial time on a multitape Turing machine, with the following property. Its input is a pair of bit strings: the code $\langle\Gamma\rangle$ of an extensive-form game, and the code of a rational vector $z\in\mathbb Q^N$. Its output is
--
--   1. the list of rows $(a, \beta)$, each read as a constraint $a\cdot x\le\beta$, of the extraction polyhedron $Q_z(\hat\varepsilon)$ attached to the profile stored in $z$, evaluated at $\hat\varepsilon = 2^{-(|\langle\Gamma\rangle|+10)^6}$; and
--   2. the zero objective vector of length $d=\sum_i d_i$, the total number of sequences.
--
--   The polyhedron is the one of the PPAD extraction step (`Ext.extRows`). Its rows are: the sequence-form equations, the coordinate floors $x_i[\sigma]\ge(\hat\varepsilon/2)^{d_i}$, the Bellman rows of the frozen best actions, the order rows of the frozen values $u_i^*$, and the ratio rows $x_i[\sigma]\le\hat\varepsilon\,x_i[\sigma']$.
--
--   This is the first algorithmic step of the extraction in the PPAD membership proof. The output is fed to an exact LP vertex oracle.
--
--   **Formalization Note** The encodings are Complexitylib's (`encPair`, `encList`, `Encoding.encRat`, bit strings via `encBits`); the input strings are the platform codes `EFG.enc` and `encRatVec`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 (2), p. 15-16 (PPAD membership: the exact equilibrium is read off a vertex of the frozen LP, Lemma 5.3/5.5).

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair

namespace ProperEqExtensive.PPADRed.EP

open ProperEqExtensive

theorem rows_poly : ∃ R : List Bool × List Bool → List (List ℚ × ℚ) × List ℚ, Turing.MultiTapeTM.ComputableInPolyTime R (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Encoding.encRat) Encoding.encRat)) (Turing.MultiTapeTM.encList Encoding.encRat)) ∧ ∀ (Γ : EFG) (N : ℕ) (z : Fin N → ℚ), R (Γ.enc, encRatVec z) = ((Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)).map (fun r => (List.ofFn r.1, r.2)), List.ofFn (fun _ : Fin Γ.dim => (0 : ℚ))) := by sorry

end ProperEqExtensive.PPADRed.EP
