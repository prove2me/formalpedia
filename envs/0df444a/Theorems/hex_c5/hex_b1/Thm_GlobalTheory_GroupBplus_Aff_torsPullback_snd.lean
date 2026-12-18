-- Prove2me | Theorems.hex_c5.hex_b1.Thm_GlobalTheory_GroupBplus_Aff_torsPullback_snd
-- name    : GlobalTheory.GroupBplus.Aff.torsPullback_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:10.100329+00:00
-- url     : https://prove2.me/theorems/c5b1216e-aa20-5bcc-aeef-3d41c09c3a9c
-- title:
--   Aff: tors Pullback snd
-- statement:
--   The Aff construction uses the tors Pullback snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L19-L28

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}

theorem GlobalTheory.GroupBplus.Aff.torsPullback_snd :
    (pullback.snd ((𝟙 G) ^ N : G ⟶ G).left η[G].left : _ ⟶ Sp R) =
      pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom := by sorry
