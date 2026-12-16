-- Prove2me | Theorems.hex_b3.hex_5e.Thm_GlobalTheory_ThKDataStab_so_fin
-- name    : GlobalTheory.ThKDataStab.so_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:05.363964+00:00
-- url     : https://prove2.me/theorems/b35e15c4-583e-5520-b1f6-d5f04f3b0f14
-- title:
--   Th KData Stab: so fin
-- statement:
--   The Th KData Stab construction uses the so fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaExistsData.lean#L82-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaExistsData.lean#L82-L114

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ed.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponentsStatement
import Definitions.hex_e9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedeanStatement
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_1f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThKDataStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ}

theorem GlobalTheory.ThKDataStab.so_fin (hK : KP) (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (hT : IsTriple B G X om om') (v : Pl F) (h : UA σ G.W.J) (hh : h ∈ UAt σ G.W (evFin F v))
    (Φ : Fn F a' (a + a')) (hΦ : Φ ∈ G.M'.So B.ψ B.τ₁) : om' (1, h) Φ ∈ G.M'.So B.ψ B.τ₁ := by sorry
