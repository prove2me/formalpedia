-- Prove2me | Theorems.hex_c8.hex_6c.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_comm_op
-- name    : Formalism.MainNotions.G.CountingStatementReduction.subOps_comm_op
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:12.52713+00:00
-- url     : https://prove2.me/theorems/c86cbba5-b35f-437a-a7ff-6507dfc9e886
-- title:
--   Counting Statement Reduction: sub Ops comm op
-- statement:
--   The Counting Statement Reduction construction uses the sub Ops comm op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1399-L1417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1399-L1417

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.subOps_comm_op (D : Formalism.BasicNotions.D7) {n' : ℕ} (Lt : Letters (Fin N)) (S S' : Set (Fin N)) (hS : S ⊆ S')
    (φ : Fin n → Fin r) (φ' : Fin n' → Fin r) (hφ : ∀ a, ∃ a', φ' a = φ a')
    (hRep : IsGLRep (subOps K Lt S φ)) (T : Set (Fin n → ℤ)) (e : Module.End K (MvPolynomial (Fin N × Fin r) K))
    (he : IsIsoProjSet (subOps K Lt S φ) T e) (a b : Fin n') :
    e * subOps K Lt S' φ' a b = subOps K Lt S' φ' a b * e := by sorry
