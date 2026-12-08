-- Prove2me | Theorems.hex_84.hex_88.Thm_P2M_GlobalTheory_ShFam_EigLoc_finrank_range_idem__d8323843a8e4
-- name    : P2M_GlobalTheory_ShFam_EigLoc_finrank_range_idem__d8323843a8e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:18:20.011261+00:00
-- url     : https://prove2.me/theorems/8488cab6-aedc-589a-ab37-e48063977bc0
-- title:
--   P2 M Global Theory Sh Fam Eig Loc finrank range idem  d8323843a8e4: P2 M Global Theory Sh Fam Eig Loc finrank range idem  d8323843a8e4
-- statement:
--   The P2 M Global Theory Sh Fam Eig Loc finrank range idem  d8323843a8e4 construction uses the P2 M Global Theory Sh Fam Eig Loc finrank range idem  d8323843a8e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStalkFactor.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStalkFactor.lean#L23-L46

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.EigLoc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieLocBasis
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap eigLat IsUnivChart scaleD sp)
attribute [local instance] Over.cartesianMonoidalCategory

theorem P2M_GlobalTheory_ShFam_EigLoc_finrank_range_idem__d8323843a8e4 {V k : Type} [CommRing V] [IsLocalRing V] [CommRing k] [IsLocalRing k] [CharZero k]
    (f : V →+* k) {n : ℕ} (e : Module.End V (Fin n → V)) (e' : Module.End k (Fin n → k)) (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (h : ∀ c, e' (f ∘ c) = f ∘ e c) :
    Module.finrank V (LinearMap.range e) = Module.finrank k (LinearMap.range e') := by sorry

alias «GlobalTheory».«ShFam».«EigLoc».«finrank_range_idem'» := P2M_GlobalTheory_ShFam_EigLoc_finrank_range_idem__d8323843a8e4
