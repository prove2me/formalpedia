-- Prove2me | Theorems.hex_7f.hex_51.Thm_GlobalTheory_LocLanglands_IsRec_surj
-- name    : GlobalTheory.LocLanglands.IsRec.surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:59:59.60032+00:00
-- url     : https://prove2.me/theorems/7f51c0a0-3b2d-5727-8d1e-f612649600ac
-- title:
--   Is Rec: surj
-- statement:
--   The Is Rec construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRecLawsSuppUnitSurj.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRecLawsSuppUnitSurj.lean#L54-L59

import Mathlib
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.SplitRead
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.LocLanglands.IsRec.surj {rc : IrrGL (w.adicCompletion E) → WD h} (H : IsRec h rc) (n : ℕ) (y : WD h)
    (hy : y.lpDim = n) : ∃ π : Irr (w.adicCompletion E) n, rc (cls (toIrrRep π)) = y := by sorry
