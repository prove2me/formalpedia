-- Prove2me | Theorems.hex_6a.hex_0f.Thm_P2M_Formalism_MainNotions_StandardLattice_tMap_symm__f0f370a4062c
-- name    : P2M_Formalism_MainNotions_StandardLattice_tMap_symm__f0f370a4062c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:40.973232+00:00
-- url     : https://prove2.me/theorems/6a0f5d5e-3045-5133-a275-beb844dac9d3
-- title:
--   P2 M Formalism Main Notions Standard Lattice t Map symm  f0f370a4062c: P2 M Formalism Main Notions Standard Lattice t Map symm  f0f370a4062c
-- statement:
--   The P2 M Formalism Main Notions Standard Lattice t Map symm  f0f370a4062c construction uses the P2 M Formalism Main Notions Standard Lattice t Map symm  f0f370a4062c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L1338-L1341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L1338-L1341

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence
variable {K V V' : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']

theorem P2M_Formalism_MainNotions_StandardLattice_tMap_symm__f0f370a4062c (e : V ≃ₗ[K] V') (M : Submodule (𝓞 K) V') : tMap e (tMap e.symm M) = M := by sorry

alias «Formalism».«MainNotions».«StandardLattice».«tMap_symm'» := P2M_Formalism_MainNotions_StandardLattice_tMap_symm__f0f370a4062c
