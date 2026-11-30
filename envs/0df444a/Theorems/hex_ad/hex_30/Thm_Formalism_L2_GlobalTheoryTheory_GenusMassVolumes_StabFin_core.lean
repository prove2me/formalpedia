-- Prove2me | Theorems.hex_ad.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_core
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:19:13.382864+00:00
-- url     : https://prove2.me/theorems/ad30024e-b94d-5c52-b40c-9af46a23abf6
-- title:
--   Stab Fin: core
-- statement:
--   The Stab Fin construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L61-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L61-L93

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.core {M : ℕ} (Λ : AddSubgroup (Fin M → Af F ⊗[F] E)) (c c' d1 d2 : 𝓞 F)
    (hup : ∀ y ∈ Λ, ∀ i, (c : F) • y i ∈ SI F E)
    (hlow : ∀ z : Fin M → Af F ⊗[F] E, (∀ i, z i ∈ SI F E) → (c' : F) • z ∈ Λ)
    (Gm Gi : Matrix (Fin M) (Fin M) (Af F ⊗[F] E)) (hGG : Gm * Gi = 1)
    (hd1 : ∀ i j, (d1 : F) • Gi i j ∈ SI F E) (hd2 : ∀ i j, (d2 : F) • Gm i j ∈ SI F E)
    (C : Matrix (Fin M) (Fin M) (Af F ⊗[F] E)) (hC : ∀ y ∈ Λ, (Gi * C * Gm).mulVec y ∈ Λ)
    (i j : Fin M) : ((c : F) * (d2 : F) * ((c' : F) * (d1 : F))) • C i j ∈ SI F E := by sorry
