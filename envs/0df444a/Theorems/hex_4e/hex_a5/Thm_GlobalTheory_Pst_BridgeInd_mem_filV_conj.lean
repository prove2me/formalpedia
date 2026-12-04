-- Prove2me | Theorems.hex_4e.hex_a5.Thm_GlobalTheory_Pst_BridgeInd_mem_filV_conj
-- name    : GlobalTheory.Pst.BridgeInd.mem_filV_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:35:08.700538+00:00
-- url     : https://prove2.me/theorems/4ea5ed36-91e9-513e-8d75-5d2d7460a64a
-- title:
--   Bridge Ind: mem fil V conj
-- statement:
--   The Bridge Ind construction uses the mem fil V conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L249-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L249-L254

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.Pst.BridgeInd.mem_filV_conj (K K' : FinExt l) (σ : GQ l) (a : ℤ) (x : V ⊗[ℚ_[l]] P.R.BdR) :
    x ∈ FilV (P.PD K) (LL := LL) (V := V) a ↔ conjdR P LL V σ x ∈ FilV (P.PD K') (LL := LL) (V := V) a := by sorry
