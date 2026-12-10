-- Prove2me | Theorems.hex_4b.hex_e1.Thm_Formalism_L2_Col_chi_ka
-- name    : Formalism.L2.Col.chi_ka
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:08:15.117566+00:00
-- url     : https://prove2.me/theorems/4be17247-4711-5add-9d2a-21b013aa88d2
-- title:
--   Col: chi ka
-- statement:
--   The Col construction uses the chi ka property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpW.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpW.lean#L26-L34

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)

theorem Formalism.L2.Col.chi_ka (u : d.what₂.Word) (hM : TilMove a u) (c : PCl d) :
    ((((classAgreement a hS hH hQ u d.R.m le_rfl).lev.chi ((tilAd a hS hH hP hQ u hM).ka c))⁻¹ : ℂˣ) : ℂ) =
      d.σ₀ (((d.lev d.R.m).chr (d.tilMv u c).2 : d.X.Kˣ) : d.X.K) := by sorry
