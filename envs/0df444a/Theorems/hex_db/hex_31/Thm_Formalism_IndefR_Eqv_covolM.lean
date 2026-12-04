-- Prove2me | Theorems.hex_db.hex_31.Thm_Formalism_IndefR_Eqv_covolM
-- name    : Formalism.IndefR.Eqv.covolM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:29.802625+00:00
-- url     : https://prove2.me/theorems/db312f8b-6301-5b4d-ad8b-3c8627d1c6cc
-- title:
--   Eqv: covol M
-- statement:
--   The Eqv construction uses the covol M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L89-L99

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.covolM (m n : ℕ) (μ : Measure (Mx D m n)) [hμ : μ.IsAddHaarMeasure] (𝓕 : Set (Mx D m n))
    (h𝓕 : IsAddFundamentalDomain (ratMx D m n) 𝓕 μ) : μ 𝓕 < ⊤ ∧ μ 𝓕 ≠ 0 := by sorry
