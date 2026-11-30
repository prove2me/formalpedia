-- Prove2me | Theorems.hex_b0.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_compat_base
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Descend.compat_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:28:42.385478+00:00
-- url     : https://prove2.me/theorems/b04791cf-35bc-5089-9196-bee81747e8dd
-- title:
--   Descend: compat base
-- statement:
--   The Descend construction uses the compat base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L312-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L312-L327

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC

theorem GlobalTheory.CompanionTheory.Ar.Flat.Descend.compat_base {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {O : Type} [CommRing O] [Algebra O Ω] {s : X ⟶ Spec (CommRingCat.of O)}
    {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X}
    {i : Ω →+* Ω'} {C : Type} [Field C] [Algebra O C] [Algebra C Ω'] {s' : X' ⟶ Spec (CommRingCat.of C)}
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (hw : f ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap O C)))
    (h2 : ξ' ≫ s' = Spec.map (CommRingCat.ofHom (algebraMap C Ω')))
    (hdom : Dominates ξ' ξ f i) (o : O) :
    i (algebraMap O Ω o) = algebraMap C Ω' (algebraMap O C o) := by sorry
