-- Prove2me | Theorems.hex_69.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodIdempotentBadPlaces_heckePart_ne_bot
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces.heckePart_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:49:32.250717+00:00
-- url     : https://prove2.me/theorems/698df558-c4e5-41c0-aedf-048c0717dd9d
-- title:
--   Good Idempotent Bad Places: hecke Part ne bot
-- statement:
--   The Good Idempotent Bad Places construction uses the hecke Part ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodIdempotentBadPlaces.lean#L129-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodIdempotentBadPlaces.lean#L129-L129

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Lev Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 LevDat P0 IsGenericPsi)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters (SSParam GoodAt typeChar centralIdem chiTame IsGeneratorFamily)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
  {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
  (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ)
  (j : ℕ) (β : GL (Fin (D.sp.W j).rank) (EAf D)) (M : Model D j)

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces.heckePart_ne_bot {c : EigSys D} (hc : c ∈ occurring θ h om ψ j β M) : heckePart θ h om ψ j β M c ≠ ⊥ := by sorry
