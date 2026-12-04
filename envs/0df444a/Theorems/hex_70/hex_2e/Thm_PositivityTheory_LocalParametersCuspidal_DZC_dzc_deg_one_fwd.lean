-- Prove2me | Theorems.hex_70.hex_2e.Thm_PositivityTheory_LocalParametersCuspidal_DZC_dzc_deg_one_fwd
-- name    : PositivityTheory.LocalParametersCuspidal.DZC.dzc_deg_one_fwd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:27:46.290558+00:00
-- url     : https://prove2.me/theorems/702eac6f-7b40-515b-b011-2a39a82ff9fc
-- title:
--   DZC: dzc deg one fwd
-- statement:
--   The DZC construction uses the dzc deg one fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DzcDegOneFwd.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DzcDegOneFwd.lean#L20-L26

import Mathlib
import Definitions.hex_e2.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DegOneOfChar
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_FixedOfCharNeBotIff
import Definitions.hex_8a.hex_fa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_TameLpOfCharIff
import Definitions.hex_33.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_LeviInductionForms
import Definitions.hex_18.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DzcDegOneFwd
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DZC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem PositivityTheory.LocalParametersCuspidal.DZC.dzc_deg_one_fwd (rc : IrrGL (w.adicCompletion E) → WD h) (hrc : IsRecLit h rc)
    (x : IrrGL (w.adicCompletion E)) (hx : x.1 = 1) :
    fixed x.rep (KOne (w.adicCompletion E) (Fin x.1)) ≠ ⊥ → IsTameWD (rc x) := by sorry
