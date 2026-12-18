-- Prove2me | Theorems.hex_85.hex_dc.Thm_GlobalTheory_ThetaProjectionLie_linT
-- name    : GlobalTheory.ThetaProjectionLie.linT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:10:24.882149+00:00
-- url     : https://prove2.me/theorems/85dc6a0e-3d9a-5e39-af8e-a34867390579
-- title:
--   Theta Projection Lie: lin T
-- statement:
--   The Theta Projection Lie construction uses the lin T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabT.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabT.lean#L21-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_cb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WStableSSup
import Definitions.hex_2b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatible
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleCharacterTwist
import Definitions.hex_6d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalNormIdentity
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLiftEquality
import Definitions.hex_1a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleThetaEquality
import Definitions.hex_9a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalLiftIdentity
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaProjectionLie
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThetaProjectionLie.linT (hKP : KP) (hT : IsTriple B G X om om') : ∀ Ψ₁ ∈ PolData B G.M, ∀ Ψ₂ ∈ PolData B G.M, ∀ c : ℂ,
    G.M.I om (Ψ₁ + Ψ₂) = G.M.I om Ψ₁ + G.M.I om Ψ₂ ∧ G.M.I om (c • Ψ₁) = c • G.M.I om Ψ₁ := by sorry
