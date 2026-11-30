-- Prove2me | Theorems.hex_91.hex_42.Thm_Formalism_L2_Theta_inv_hom
-- name    : Formalism.L2.Theta.inv_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:04.484395+00:00
-- url     : https://prove2.me/theorems/91427017-5d88-52bc-9d4e-dcebb98c253b
-- title:
--   Theta: inv hom
-- statement:
--   The Theta construction uses the inv hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L29-L48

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

theorem Formalism.L2.Theta.inv_hom (hc : ∀ a, c (c a) = a) (J g : Matrix (Fin n) (Fin n) R) (K h : Matrix (Fin m) (Fin m) R)
    (hg : (g.map c)ᵀ * J * g = J) (hh : (h.map c)ᵀ * K * h = K) (x y : Matrix (Fin n) (Fin m) R) :
    (((g.map c * x * hᵀ).map c)ᵀ * Jᵀ * (g.map c * y * hᵀ) * Kᵀ).trace = ((x.map c)ᵀ * Jᵀ * y * Kᵀ).trace := by sorry
