-- Prove2me | Theorems.hex_d4.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FlagConst_exists_cst__4bb797eb1441
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_FlagConst_exists_cst__4bb797eb1441
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:10:29.87475+00:00
-- url     : https://prove2.me/theorems/d4fb8f5b-c721-527b-876f-04dbe6f1b912
-- title:
--   P2 M Global Theory Companion Theory Ar Flag Const exists cst  4bb797eb1441: P2 M Global Theory Companion Theory Ar Flag Const exists cst  4bb797eb1441
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flag Const exists cst  4bb797eb1441 construction uses the P2 M Global Theory Companion Theory Ar Flag Const exists cst  4bb797eb1441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicConstantsInRange.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicConstantsInRange.lean#L48-L76

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_0a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem P2M_GlobalTheory_CompanionTheory_Ar_FlagConst_exists_cst__4bb797eb1441 {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
    {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y) :
    ∃ cst₀ : c.F →+* 𝔐.Ω₀, 𝔐.fn.comp cst₀ = 𝔐.cst ∧
      𝔐.ξ₀ ≫ Y.s = spMap (cst₀.comp (algebraMap (𝓞 c.F) c.F)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«FlagConst».«exists_cst₀» := P2M_GlobalTheory_CompanionTheory_Ar_FlagConst_exists_cst__4bb797eb1441
