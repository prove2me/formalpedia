-- Prove2me | Theorems.hex_d0.hex_ae.Thm_GlobalTheory_TransportFrame_isFactorAH_transport
-- name    : GlobalTheory.TransportFrame.isFactorAH_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:28.161234+00:00
-- url     : https://prove2.me/theorems/d0ae3743-39c4-5c17-9f7c-5ee56a582eac
-- title:
--   Transport Frame: is Factor AH transport
-- statement:
--   The Transport Frame construction uses the is Factor AH transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertFrameOfLineBundleIso.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertFrameOfLineBundleIso.lean#L156-L168

import Mathlib
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_56.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFrameOfLineBundleIso
import Theorems.hex_98.hex_7c.Thm_GlobalTheory_ArcTransport_transport
import Theorems.hex_68.hex_0c.Thm_GlobalTheory_KosResidueExact_transport
import Theorems.hex_29.hex_05.Thm_GlobalTheory_OneBasis_ShortSum_transport
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_SecMove_transport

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.TransportFrame
open ReciprocityTheory.ChartRestriction.G.TB.ValAt
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ} {L L' : LB A.left}

theorem GlobalTheory.TransportFrame.isFactorAH_transport (u' : HolUnif A L' g) (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' L) (hw : w.IsGen)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ' : u'.Λ → ℂ} (h : GlobalTheory.TorusRM.IsFactorAH u' Hm χ') :
    GlobalTheory.TorusRM.IsFactorAH (transport u' hL hL' w hw) Hm χ' := by sorry
