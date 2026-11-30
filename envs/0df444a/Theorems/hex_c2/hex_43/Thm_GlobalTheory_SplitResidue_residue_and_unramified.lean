-- Prove2me | Theorems.hex_c2.hex_43.Thm_GlobalTheory_SplitResidue_residue_and_unramified
-- name    : GlobalTheory.SplitResidue.residue_and_unramified
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T20:22:45.685707+00:00
-- url     : https://prove2.me/theorems/c243bb05-ff25-4e9b-b1d0-815ac77c052e
-- title:
--   Split Residue: residue and unramified
-- statement:
--   The Split Residue construction uses the residue and unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardEqNcardPrimesOver.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardEqNcardPrimesOver.lean#L33-L54

import Mathlib
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianPerpSubgroup
import Definitions.hex_d5.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_ColumnDimensionRational
import Definitions.hex_cc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemHatSmul
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEqNcardPrimesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColCmp
open GlobalTheory GlobalTheory.SplitResidue

theorem GlobalTheory.SplitResidue.residue_and_unramified : ∀ (E : Type) [Field E] [NumberField E] (g : ℕ), g.Prime →
    FlagUnipotentStabilizers.SplitsCompletely E g →
    ∀ w : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ w.asIdeal →
      Nonempty ((𝓞 E ⧸ w.asIdeal) ≃+* ZMod g) ∧ (g : 𝓞 E) ∉ w.asIdeal ^ 2 := by sorry
