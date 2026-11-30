-- Prove2me | Theorems.hex_d3.hex_1f.Thm_P2M_Formalism_L2_Theta_inv_hom__3b1c7bffb1b7
-- name    : P2M_Formalism_L2_Theta_inv_hom__3b1c7bffb1b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:58.939547+00:00
-- url     : https://prove2.me/theorems/d31f639d-7da4-557a-b6df-d6c0c9ce67e8
-- title:
--   P2 M Formalism L2 Theta inv hom  3b1c7bffb1b7: P2 M Formalism L2 Theta inv hom  3b1c7bffb1b7
-- statement:
--   The P2 M Formalism L2 Theta inv hom  3b1c7bffb1b7 construction uses the P2 M Formalism L2 Theta inv hom  3b1c7bffb1b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L50-L65

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] (c : R →+* R) {n m : ℕ}

theorem P2M_Formalism_L2_Theta_inv_hom__3b1c7bffb1b7 (hc : ∀ a, c (c a) = a) (J g : Matrix (Fin n) (Fin n) R) (K h : Matrix (Fin m) (Fin m) R)
    (hg : (g.map c)ᵀ * J * g = J) (hh : (h.map c)ᵀ * K * h = K) (x y : Matrix (Fin n) (Fin m) R) :
    (((g * x * (h.map c)ᵀ).map c)ᵀ * J * (g * y * (h.map c)ᵀ) * K).trace = ((x.map c)ᵀ * J * y * K).trace := by sorry

alias «Formalism».«L2».«Theta».«inv_hom'» := P2M_Formalism_L2_Theta_inv_hom__3b1c7bffb1b7
