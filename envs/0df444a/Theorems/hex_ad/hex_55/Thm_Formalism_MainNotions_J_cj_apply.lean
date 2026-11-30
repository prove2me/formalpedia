-- Prove2me | Theorems.hex_ad.hex_55.Thm_Formalism_MainNotions_J_cj_apply
-- name    : Formalism.MainNotions.J.cj_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:03:11.918597+00:00
-- url     : https://prove2.me/theorems/ad557857-de2d-4b4a-a308-4961ce251339
-- title:
--   J: cj apply
-- statement:
--   The J construction uses the cj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLa.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLa.lean#L38-L38

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_62.hex_e9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence
variable {K V V' : Type} [Field K] [NumberField K] [StarRing K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem Formalism.MainNotions.J.cj_apply (φ : V ≃ₗ[K] V') (g : V ≃ₗ[K] V) (y : V') : cj φ g y = φ (g (φ.symm y)) := by sorry
