-- Prove2me | Theorems.hex_6f.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_sec__ruleTop_ebdd555fabca
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_sec__ruleTop_ebdd555fabca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:07.144577+00:00
-- url     : https://prove2.me/theorems/6fe778c1-96f7-5f39-94a0-e633bc19a64c
-- title:
--   P2 M Global Theory Companion Theory Ar Onto Def sec  rule Top ebdd555fabca: P2 M Global Theory Companion Theory Ar Onto Def sec  rule Top ebdd555fabca
-- statement:
--   The P2 M Global Theory Companion Theory Ar Onto Def sec  rule Top ebdd555fabca construction uses the P2 M Global Theory Companion Theory Ar Onto Def sec  rule Top ebdd555fabca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L132-L138

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OntoDef
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.CompHS
open GlobalTheory.AllWt (secZ exOf)
open GlobalTheory.FlagMod (FlagCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y)
variable {X} {e : Ix Dw → ℤ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_sec__ruleTop_ebdd555fabca (s : H0 (flagStr X) (X.LL e) ⊤) (Z : Comp Xo c) :
    sec₀ X Z e ⟨ruleTop X e s, ruleTop_mem_secZ s⟩ = restr le_top (H0.pull (inc₀ X Z) le_top s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«OntoDef».«sec₀_ruleTop» := P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_sec__ruleTop_ebdd555fabca
