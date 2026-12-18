-- Prove2me | Theorems.hex_85.hex_b6.Thm_GlobalTheory_HopfFitt_map_det_diag_sub
-- name    : GlobalTheory.HopfFitt.map_det_diag_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:31.478357+00:00
-- url     : https://prove2.me/theorems/85b694b7-21d0-5ae4-aa67-3e473e9029b5
-- title:
--   Hopf Fitt: map det diag sub
-- statement:
--   The Hopf Fitt construction uses the map det diag sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCartierDual.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCartierDual.lean#L26-L35

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_cd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCartierDual
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HopfFitt

theorem GlobalTheory.HopfFitt.map_det_diag_sub {D S : Type} [CommRing D] [CommRing S] (f : D →+* S) {n : ℕ} (β : D)
    (A : Matrix (Fin n) (Fin n) D) (hA : ∀ i j, f (A i j) = 0) :
    f (Matrix.diagonal (fun _ => β) - A).det = f β ^ n := by sorry
