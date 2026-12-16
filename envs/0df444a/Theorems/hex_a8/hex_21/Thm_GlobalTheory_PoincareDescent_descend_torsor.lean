-- Prove2me | Theorems.hex_a8.hex_21.Thm_GlobalTheory_PoincareDescent_descend_torsor
-- name    : GlobalTheory.PoincareDescent.descend_torsor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:11.903549+00:00
-- url     : https://prove2.me/theorems/a82146ac-b5f5-5ab1-bd9f-ddd6f354945d
-- title:
--   Poincare Descent: descend torsor
-- statement:
--   The Poincare Descent construction uses the descend torsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleDescendsAlongIsogenyTorsor.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleDescendsAlongIsogenyTorsor.lean#L19-L51

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_7a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorSquare
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlatStatement
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogenyStatement
import Definitions.hex_6a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleDescendsAlongIsogenyTorsor
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PoincareDescent

theorem GlobalTheory.PoincareDescent.descend_torsor : ∀ (K : Type) [Field K] [IsAlgClosed K] (A A' B N : Over (Sp K)) [GrpObj A] [GrpObj A'] [GrpObj B] [GrpObj N] (P : LB (A ⊗ B).left) (i : N ⟶ A) (q : A ⟶ A'), IsAbelianScheme A → IsAbelianScheme A' → IsAbelianScheme B → P.IsLB → IsAdditive P → Triv (ev P (𝟙 A) (1 : A ⟶ B)) → IsMonHom i → IsMonHom q → IsFinite q.left → Flat q.left → Surjective q.left → IsPullback (fst A N) (fst A N * (snd A N ≫ i)) q q → Triv (ev P (fst N B ≫ i) (snd N B)) → ∃ P₀ : LB (A' ⊗ B).left, P₀.IsLB ∧ LBIso (ev P₀ (fst A B ≫ q) (snd A B)) P := by sorry
