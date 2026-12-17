-- Prove2me | Theorems.hex_62.hex_0a.Thm_GlobalTheory_BdClass_bd_form_eq
-- name    : GlobalTheory.BdClass.bd_form_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:46.137641+00:00
-- url     : https://prove2.me/theorems/620a32f9-8330-5ed1-8598-62c4c27a779f
-- title:
--   Bd Class: bd form eq
-- statement:
--   The Bd Class construction uses the bd form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChernFormSmoothFunctionExists.lean#L17-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChernFormSmoothFunctionExists.lean#L17-L67

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmoothStatement
import Definitions.hex_88.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorRelationIntegralScalingStatement
import Definitions.hex_29.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChernFormSmoothFunctionExists
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section

theorem GlobalTheory.BdClass.bd_form_eq : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D) (x : GlobalTheory.ShFam.ToroidalCompactificationData O.s) (P : PolOf x O.Φ),
    O.CoreWith x P → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y) (R : O.Reads A T H) (c : O.s.Comp)
    (σ : Fin ((T.M c).n + 1)) (m : (GlobalTheory.TrueGeo.cxSt D.what₂.LL).Met (O.var c) ((R.man c).ε σ) (P.bd c))
    (L : ReciprocityTheory.AnForm.M.LocPot ((T.M c).X σ)), IsPot ((R.man c).pt σ) m L →
    ReciprocityTheory.AnForm.M.IsPotential ((T.M c).A σ) L → ∃ g : (T.M c).X σ → ℝ, ((T.M c).A σ).Smooth g ∧
      LeviEq ((T.M c).A σ) L ((T.F c).th A.dir σ + ((T.F c).a σ).rsmul (-1) + ReciprocityTheory.AnForm.M.LocPot.ofFun g) := by sorry
