-- Prove2me | Theorems.hex_b4.hex_c4.Thm_GlobalTheory_ThK_Dbl_isHecke_nu
-- name    : GlobalTheory.ThK.Dbl.isHecke_nu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:25:54.372751+00:00
-- url     : https://prove2.me/theorems/b4c4e8c2-3fc1-529d-915f-ef1ee238e270
-- title:
--   Dbl: is Hecke nu
-- statement:
--   The Dbl construction uses the is Hecke nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/GoodNe.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/GoodNe.lean#L20-L22

import Mathlib
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizer
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_44.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrder
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPrimeDegreeOne
import Definitions.hex_91.hex_0a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_GoodNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThK.Dbl.isHecke_nu (h : IsTriple B G X om om') : IsHecke F E X.ν := by sorry
