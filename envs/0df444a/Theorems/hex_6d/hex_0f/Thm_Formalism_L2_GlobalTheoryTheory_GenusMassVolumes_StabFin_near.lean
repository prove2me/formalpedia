-- Prove2me | Theorems.hex_6d.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_near
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.near
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:22.445588+00:00
-- url     : https://prove2.me/theorems/6d0fef25-fb18-5a37-8ca2-8ce89f9c7eb9
-- title:
--   Stab Fin: near
-- statement:
--   The Stab Fin construction uses the near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L465-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L465-L485

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.near (W : Formalism.BasicNotions.HSpace E) (c c' : 𝓞 F) (hc0 : (c : F) ≠ 0) (hc0' : (c' : F) ≠ 0)
    (hup : ∀ y ∈ latHat F E (crd W), ∀ i, (c : F) • y i ∈ SI F E)
    (hlow : ∀ z : Fin W.rank → Af F ⊗[F] E, (∀ i, z i ∈ SI F E) → (c' : F) • z ∈ latHat F E (crd W))
    (X : Matrix (Fin W.rank) (Fin W.rank) (Af F ⊗[F] E))
    (hX : ∀ i j, ((c : F) * (c' : F))⁻¹ • (X i j - (1 : Matrix (Fin W.rank) (Fin W.rank) (Af F ⊗[F] E)) i j) ∈ SI F E)
    (y : Fin W.rank → Af F ⊗[F] E) (hy : y ∈ latHat F E (crd W)) : X.mulVec y ∈ latHat F E (crd W) := by sorry
