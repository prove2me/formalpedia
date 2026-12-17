-- Prove2me | Theorems.hex_c0.hex_02.Thm_GlobalTheory_T_weil_pairing_adjoint_endomorphism
-- name    : GlobalTheory.T.weil_pairing_adjoint_endomorphism
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:47:41.893579+00:00
-- url     : https://prove2.me/theorems/c002c47c-d5d5-58dd-9495-43b0a40c0e1c
-- title:
--   T: weil pairing adjoint endomorphism
-- statement:
--   The T construction uses the weil pairing adjoint endomorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingAdjointEndomorphismStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingAdjointEndomorphismStatement.lean#L11-L12

import Mathlib
import Definitions.hex_69.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphism
import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphismStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_pairing_adjoint_endomorphism : GlobalTheory.Published.CubeTheorem → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A → ∀ (P : LB (A ⊗ A).left), IsDual A A P → ∀ (𝒜 : PDivGroup p K) (t : 𝒜.TorsionTower A) (w : 𝒜 ⟶ 𝒜.dual), IsWeilHom t t P w → ∀ (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'], LBIso (ev P (fst A A ≫ f) (snd A A)) (ev P (fst A A) (snd A A ≫ f')) → t.map t f ≫ w = w ≫ dualHom _ _ (t.map t f') := by sorry
