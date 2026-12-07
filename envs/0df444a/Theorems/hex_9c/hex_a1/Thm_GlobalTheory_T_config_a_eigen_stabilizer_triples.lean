-- Prove2me | Theorems.hex_9c.hex_a1.Thm_GlobalTheory_T_config_a_eigen_stabilizer_triples
-- name    : GlobalTheory.T.config_a_eigen_stabilizer_triples
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:19:54.787269+00:00
-- url     : https://prove2.me/theorems/9ca1ae93-3080-587d-8839-c8dc901fd142
-- title:
--   T: config a eigen stabilizer triples
-- statement:
--   The T construction uses the config a eigen stabilizer triples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerTriplesStatement.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerTriplesStatement.lean#L14-L22

import Mathlib
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerTriples
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerTriplesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_a_eigen_stabilizer_triples : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      ∃ U : AddSubgroup (Fin b × Fin (b + a') → AF F), IsOpen (U : Set (Fin b × Fin (b + a') → AF F)) ∧
        ∀ u ∈ U, (∀ i, (u i).1 = 0) → ∀ (k : K) (l : (AE F E)ˣ) (x : Fin b × Fin (b + a') → AF F),
          e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ)) (x + u) = e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ)) x := by sorry
