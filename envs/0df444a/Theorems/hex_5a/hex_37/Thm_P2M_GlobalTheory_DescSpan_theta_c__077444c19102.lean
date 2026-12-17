-- Prove2me | Theorems.hex_5a.hex_37.Thm_P2M_GlobalTheory_DescSpan_theta_c__077444c19102
-- name    : P2M_GlobalTheory_DescSpan_theta_c__077444c19102
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:20.500514+00:00
-- url     : https://prove2.me/theorems/5a37a2ed-b22e-5ff8-98e6-87175c1bb365
-- title:
--   P2 M Global Theory Desc Span theta c  077444c19102: P2 M Global Theory Desc Span theta c  077444c19102
-- statement:
--   The P2 M Global Theory Desc Span theta c  077444c19102 construction uses the P2 M Global Theory Desc Span theta c  077444c19102 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierMultipleGlobalSectionsEqSpanRegularLattic.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierMultipleGlobalSectionsEqSpanRegularLattic.lean#L40-L46

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_a2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsEqSpanRegularLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.DescSpan

theorem P2M_GlobalTheory_DescSpan_theta_c__077444c19102 (σ : Setup) (x : Sp σ.R) (r : σ.R) :
    σ.θ x (σ.c₀ r) = Desc.cst (σ.C x).G.hom (σ.ρ x r) := by sorry

alias «GlobalTheory».«DescSpan».«theta_c₀» := P2M_GlobalTheory_DescSpan_theta_c__077444c19102
