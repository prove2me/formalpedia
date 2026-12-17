-- Prove2me | Theorems.hex_d9.hex_69.Thm_GlobalTheory_TwU_Rigid_not_topLev_neg
-- name    : GlobalTheory.TwU.Rigid.not_topLev_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:25.755493+00:00
-- url     : https://prove2.me/theorems/d9699516-23f9-5d35-9553-84e266c0608a
-- title:
--   Rigid: not top Lev neg
-- statement:
--   The Rigid construction uses the not top Lev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L522-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L522-L530

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LatticeStabLocal_IsComb_neg
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.Rigid
open _root_.Formalism.UG _root_.Formalism.L2.Col _root_.Formalism.L2.PairingIndexBounds.F _root_.Formalism.MainNotions.G.KAat _root_.Formalism.L2.Forms _root_.Formalism.L2.Ker _root_.Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix _root_.Formalism.BasicNotions _root_.Formalism.MainNotions _root_.Formalism.MainNotions.G
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}

theorem GlobalTheory.TwU.Rigid.not_topLev_neg {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
    (j : ℕ) (P : rowSG Pr sel mu) (z : X.K) : ¬ TopLev (R := R) Ch sel mu cst j P (LinearEquiv.neg X.E) z := by sorry
