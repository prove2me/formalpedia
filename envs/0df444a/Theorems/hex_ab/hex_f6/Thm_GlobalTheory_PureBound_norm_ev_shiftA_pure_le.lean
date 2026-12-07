-- Prove2me | Theorems.hex_ab.hex_f6.Thm_GlobalTheory_PureBound_norm_ev_shiftA_pure_le
-- name    : GlobalTheory.PureBound.norm_ev_shiftA_pure_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:58.125586+00:00
-- url     : https://prove2.me/theorems/abf6c4f8-e222-56c8-9925-4730c24551ac
-- title:
--   Pure Bound: norm ev shift A pure le
-- statement:
--   The Pure Bound construction uses the norm ev shift A pure le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigASchwartzLocalEval.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigASchwartzLocalEval.lean#L27-L53

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentityStatement
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecondStatement
import Definitions.hex_6c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThirdStatement
import Definitions.hex_87.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEval
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_DiffDecay_Tame_decay
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PureBound

theorem GlobalTheory.PureBound.norm_ev_shiftA_pure_le : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F), ∀ S : Set (SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
      IsCompact S → ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ (l : (AE F E)ˣ) (y : Fin b × Fin (b + a') → AF F),
        ‖e (G.M.co.rho B.ψ (shiftA H H' l) (pureA F f g)) y‖ ≤ C * GlobalTheory.IdeleDecay.decay F E N m l := by sorry
