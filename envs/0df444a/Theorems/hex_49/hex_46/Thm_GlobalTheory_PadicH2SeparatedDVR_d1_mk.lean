-- Prove2me | Theorems.hex_49.hex_46.Thm_GlobalTheory_PadicH2SeparatedDVR_d1_mk
-- name    : GlobalTheory.PadicH2SeparatedDVR.d1_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:43.379137+00:00
-- url     : https://prove2.me/theorems/49460417-b780-5e59-bb3d-74c7aeabc3ae
-- title:
--   Padic H2 Separated DVR: d1 mk
-- statement:
--   The Padic H2 Separated DVR construction uses the d1 mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwoCocycleMemCoboundariesOfModUniformizerPow.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwoCocycleMemCoboundariesOfModUniformizerPow.lean#L31-L38

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_4e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleMemCoboundariesOfModUniformizerPow
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
open GlobalTheory GlobalTheory.PadicH2SeparatedDVR
open GlobalTheory.LocDualInt

theorem GlobalTheory.PadicH2SeparatedDVR.d1_mk {O : Type} [CommRing O] {G : Type} [Group G] (ε : G →* Oˣ) (ϖ : O) (n : ℕ)
    (b : G → O) :
    d1 (quotRep (twist ε O) ϖ n) (fun g => Submodule.Quotient.mk (b g)) =
      fun p => Submodule.Quotient.mk (d1 (twist ε O) b p) := by sorry
