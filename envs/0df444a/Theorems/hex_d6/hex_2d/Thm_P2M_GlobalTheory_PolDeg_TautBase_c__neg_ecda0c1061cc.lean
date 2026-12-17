-- Prove2me | Theorems.hex_d6.hex_2d.Thm_P2M_GlobalTheory_PolDeg_TautBase_c__neg_ecda0c1061cc
-- name    : P2M_GlobalTheory_PolDeg_TautBase_c__neg_ecda0c1061cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:34.987868+00:00
-- url     : https://prove2.me/theorems/d62d218c-ba5c-50fa-8839-70c8799c9c56
-- title:
--   P2 M Global Theory Pol Deg Taut Base c  neg ecda0c1061cc: P2 M Global Theory Pol Deg Taut Base c  neg ecda0c1061cc
-- statement:
--   The P2 M Global Theory Pol Deg Taut Base c  neg ecda0c1061cc construction uses the P2 M Global Theory Pol Deg Taut Base c  neg ecda0c1061cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsOfPoint.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsOfPoint.lean#L130-L134

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
attribute [instance] TautBase.grp TautBase.comm

theorem P2M_GlobalTheory_PolDeg_TautBase_c__neg_ecda0c1061cc {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W) (a : Fin T.r → ℤ) :
    T.c₀ (-a) = (T.c₀ a)⁻¹ := by sorry

alias «GlobalTheory».«PolDeg».«TautBase».«c₀_neg» := P2M_GlobalTheory_PolDeg_TautBase_c__neg_ecda0c1061cc
