-- Prove2me | Theorems.hex_52.hex_c5.Thm_GlobalTheory_ParRay_nfOf
-- name    : GlobalTheory.ParRay.nfOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:59.997741+00:00
-- url     : https://prove2.me/theorems/52c59c94-f5f9-530d-b4f0-09f79e6c5d19
-- title:
--   Par Ray: nf Of
-- statement:
--   The Par Ray construction uses the nf Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOfFinOrderFbar.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOfFinOrderFbar.lean#L13-L14

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParRay
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial

theorem GlobalTheory.ParRay.nfOf {M : Fld} (h : FiniteDimensional ℚ M) : NumberField M := by sorry
