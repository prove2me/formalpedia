-- Prove2me | Theorems.hex_cd.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_Avac_form_apply
-- name    : PositivityTheory.SiegelWeilFormula.Avac.form_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:23.465385+00:00
-- url     : https://prove2.me/theorems/cd9de890-ce98-53c9-a5cf-ff566c50c76f
-- title:
--   Avac: form apply
-- statement:
--   The Avac construction uses the form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/SubMulRight.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/SubMulRight.lean#L37-L47

import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Definitions.hex_b5.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_SubMulRight
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Avac.form_apply {n : ℕ} (c : AE F E →+* AE F E) (ε : AE F E)
    (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) (x y : Fin n ⊕ Fin n) :
    (Nᵀ * Jm n ε * N.map c) x y =
      ∑ k, (ε * N (Sum.inr k) x * c (N (Sum.inl k) y) + N (Sum.inl k) x * c (N (Sum.inr k) y)) := by sorry
