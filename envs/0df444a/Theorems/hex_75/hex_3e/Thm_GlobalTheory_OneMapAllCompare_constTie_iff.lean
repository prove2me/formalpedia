-- Prove2me | Theorems.hex_75.hex_3e.Thm_GlobalTheory_OneMapAllCompare_constTie_iff
-- name    : GlobalTheory.OneMapAllCompare.constTie_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:32.592+00:00
-- url     : https://prove2.me/theorems/753ef609-eb45-5ca9-908f-a3ac45914922
-- title:
--   One Map All Compare: const Tie iff
-- statement:
--   The One Map All Compare construction uses the const Tie iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapAllComparison.lean#L306-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapAllComparison.lean#L306-L315

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
variable (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ)
variable {T R κ v₀ O ph}

theorem GlobalTheory.OneMapAllCompare.constTie_iff (hS : ∀ i t, ScalarExtends T R i t) :
    IotaEmbeddingColumns.ConstTie T R κ v₀ ↔ ∀ i : Fin D.R.m, (∃ cc z, ∃ O' : OMDat T.toCore R i T0 id, Common κ v₀ O' cc z) →
      ∃ z, ∃ O' : OMDat T.toCore R i T0 id, Common κ v₀ O' (T.cE ((i : ℕ) + 1) T.toCore.σ₀) z := by sorry
