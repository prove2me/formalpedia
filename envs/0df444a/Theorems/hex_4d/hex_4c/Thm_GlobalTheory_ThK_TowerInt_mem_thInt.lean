-- Prove2me | Theorems.hex_4d.hex_4c.Thm_GlobalTheory_ThK_TowerInt_mem_thInt
-- name    : GlobalTheory.ThK.TowerInt.mem_thInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:49.530259+00:00
-- url     : https://prove2.me/theorems/4d4cace2-5576-57f1-90bc-5191798a38f9
-- title:
--   Tower Int: mem th Int
-- statement:
--   The Tower Int construction uses the mem th Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemThInt.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemThInt.lean#L27-L30

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TowerInt
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.TowerInt.mem_thInt {B : Base F E} {χX χW : Chr F E} {n m r s r' s' : ℕ} {X : Spc F E n} {Y : Spc F E m} {M : Model σ X Y}
    {om : Rep σ X Y} (h : IsPair B M χX χW om r s r' s') {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin m)) :
    M.I om Φ ∈ ThInt σ B χX χW Y n r s := by sorry
