-- Prove2me | Theorems.hex_ac.hex_6e.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_det_C_sq
-- name    : PositivityTheory.RgUd.TP.Nil.Orb.Mod.det_C_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:02.53786+00:00
-- url     : https://prove2.me/theorems/ac6ea96d-2cc3-5937-8b0b-7e4dae6703c7
-- title:
--   Mod: det C sq
-- statement:
--   The Mod construction uses the det C sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L25-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L25-L91

import Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Nil.Orb.Mod.det_C_sq (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
    (hτ : IsTau Z τ) (g : GL (Fin n) k) (hg : g ∈ Gz Z) :
    LinearMap.det ((adL g).restrict (cC_inv Z g hg)) ^ 2 = 1 := by sorry
