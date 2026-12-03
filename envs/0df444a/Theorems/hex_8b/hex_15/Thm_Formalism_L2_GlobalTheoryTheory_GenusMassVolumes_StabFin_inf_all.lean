-- Prove2me | Theorems.hex_8b.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_inf_all
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.inf_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:48.968432+00:00
-- url     : https://prove2.me/theorems/8b15f86a-5c9b-5b19-82c9-1f5710535db0
-- title:
--   Stab Fin: inf all
-- statement:
--   The Stab Fin construction uses the inf all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L621-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L621-L639

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.inf_all (σ : E →ₐ[F] E) (hσ : ∀ a, σ a = star a)
    (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (W : Formalism.BasicNotions.HSpace E) (hW : W.SigOK) (τ : E →+* ℂ) (hτs : ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hsig : W.sig τ = (W.rank, 0)) (θ : Ainf F ⊗[F] E →+* ℂ) (hθ : IsInfEmb τ θ)
    (A : Matrix (Fin W.rank ⊕ Fin 0) (Fin W.rank) ℂ)
    (hA : A.conjTranspose * Formalism.UG.Jpq W.rank 0 * A = W.gram.map τ) (h : HA (AF F) σ W.gram) :
    ∃ b ∈ (Set.univ : Set (Formalism.BasicNotions.UpqT W.rank 0)),
      Formalism.BasicNotions.UpqT.mat b * A = A * infMat σ W.gram θ h := by sorry
