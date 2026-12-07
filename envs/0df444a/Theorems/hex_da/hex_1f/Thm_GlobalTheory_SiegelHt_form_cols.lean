-- Prove2me | Theorems.hex_da.hex_1f.Thm_GlobalTheory_SiegelHt_form_cols
-- name    : GlobalTheory.SiegelHt.form_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:48:10.639927+00:00
-- url     : https://prove2.me/theorems/da1fded4-0e0f-56da-958a-d3488076377e
-- title:
--   Siegel Ht: form cols
-- statement:
--   The Siegel Ht construction uses the form cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelDomainReduction.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelDomainReduction.lean#L57-L64

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementUnitaryMatrixIdentityStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementArchimedeanMatrixFormStatement
import Definitions.hex_f1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetArchimedeanNormBoundStatement
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory GlobalTheory.SiegelHt

theorem GlobalTheory.SiegelHt.form_cols {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {n q : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (U V : Matrix (Fin n) (Fin q) E) (i j : Fin q) :
    form σ J (fun k => U k i) (fun k => V k j) =
      σ ((Formalism.UG.cT (σ : E →+* E) U * ((1 : E) • J.map σ) * V) i j) := by sorry
