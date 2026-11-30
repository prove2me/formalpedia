-- Prove2me | Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_mem_SigG
-- name    : Formalism.MainNotions.BlochKatoReduction.Gen.mem_SigG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:30:37.15158+00:00
-- url     : https://prove2.me/theorems/5243d80a-7181-4b60-867c-eea7d0c883d6
-- title:
--   Gen: mem Sig G
-- statement:
--   The Gen construction uses the mem Sig G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BlochKatoPhases.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BlochKatoPhases.lean#L116-L118

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_a0.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuInf
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoReduction
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)

theorem Formalism.MainNotions.BlochKatoReduction.Gen.mem_SigG (i : X.Tw) (s : X.Sig i) : s ∈ SigG bkP i ↔ goodS bkP i s := by sorry
