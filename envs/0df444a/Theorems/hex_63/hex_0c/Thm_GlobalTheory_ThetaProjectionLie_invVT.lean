-- Prove2me | Theorems.hex_63.hex_0c.Thm_GlobalTheory_ThetaProjectionLie_invVT
-- name    : GlobalTheory.ThetaProjectionLie.invVT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:04.554492+00:00
-- url     : https://prove2.me/theorems/630c5545-d998-5585-93be-0865dfdbcb44
-- title:
--   Theta Projection Lie: inv VT
-- statement:
--   The Theta Projection Lie construction uses the inv VT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabT.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabT.lean#L56-L66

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.ThetaProjectionLie.invVT (hK : KP) (hT : IsTriple B G X om om') : ∀ Φ ∈ PolData B G.M,
    (∀ v : Pl F, ∀ g ∈ UAt σ G.V (evFin F v), G.M.I om (om (g, 1) Φ) = G.M.I om Φ) ∧
    ∀ k ∈ KInf σ G.V B.emb, G.M.I om (om (k, 1) Φ) = G.M.I om Φ := by sorry
