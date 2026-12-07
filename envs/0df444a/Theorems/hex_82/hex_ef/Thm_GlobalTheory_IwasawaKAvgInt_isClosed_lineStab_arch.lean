-- Prove2me | Theorems.hex_82.hex_ef.Thm_GlobalTheory_IwasawaKAvgInt_isClosed_lineStab_arch
-- name    : GlobalTheory.IwasawaKAvgInt.isClosed_lineStab_arch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:43.788164+00:00
-- url     : https://prove2.me/theorems/82efb782-aa63-58c4-bb0f-296856d18382
-- title:
--   Iwasawa KAvg Int: is Closed line Stab arch
-- statement:
--   The Iwasawa KAvg Int construction uses the is Closed line Stab arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedLineStabilizer.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedLineStabilizer.lean#L14-L19

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLineStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
open GlobalTheory GlobalTheory.IwasawaKAvgInt

theorem GlobalTheory.IwasawaKAvgInt.isClosed_lineStab_arch : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (X : Spc F E n) (x : Fin n → E), x ≠ 0 →
    IsClosed (lineStab σ X x : Set (UAtSub σ X (evI F))) := by sorry
