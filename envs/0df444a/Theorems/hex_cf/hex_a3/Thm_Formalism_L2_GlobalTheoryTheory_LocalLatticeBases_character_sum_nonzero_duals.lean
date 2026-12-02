-- Prove2me | Theorems.hex_cf.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_character_sum_nonzero_duals
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.character_sum_nonzero_duals
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:45:09.015088+00:00
-- url     : https://prove2.me/theorems/cfa3d5fd-ea4b-5770-bba8-d2a2f7e51a89
-- title:
--   Local Lattice Bases: character sum nonzero duals
-- statement:
--   The Local Lattice Bases construction uses the character sum nonzero duals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L18-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L18-L79

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.character_sum_nonzero_duals {k M V : Type} [Field k] [Fintype k] [DecidableEq k] [AddCommGroup M] [Module k M] [Fintype (Module.Dual k M)]
    [AddCommGroup V] [Module ℂ V] (ψ : AddChar k ℂ) (te : M) (Tg : Module.Dual k M → V)
    (hZ : ∀ g : Module.Dual k M, g ≠ 0 → ∑ a : kˣ, Tg ((a : k) • g) = 0) :
    ∑ g ∈ Finset.univ.filter (fun g : Module.Dual k M => g ≠ 0), ψ (g te) • Tg g =
      ∑ g ∈ Finset.univ.filter (fun g : Module.Dual k M => g te = 1), ∑ a : kˣ, ψ (a : k) • Tg ((a : k) • g) := by sorry
