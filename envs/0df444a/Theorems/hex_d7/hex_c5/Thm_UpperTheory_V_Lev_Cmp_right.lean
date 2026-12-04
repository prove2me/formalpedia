-- Prove2me | Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right
-- name    : UpperTheory.V.Lev.Cmp.right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:14:33.487454+00:00
-- url     : https://prove2.me/theorems/d7c5f5d8-0c13-5bd4-8901-84d0a61287d5
-- title:
--   Cmp: right
-- statement:
--   The Cmp construction uses the right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/AbW.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/AbW.lean#L23-L23

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_AbW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.V UpperTheory.V.Lev
variable {K Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum (𝓞 K)} {h : IsPlaceOver A v}

theorem UpperTheory.V.Lev.Cmp.right {x y : WD h} (c : Cmp x y) (a : AbW y) : x = y := by sorry
