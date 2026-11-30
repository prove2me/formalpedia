-- Prove2me | Theorems.hex_ad.hex_78.Thm_GlobalTheory_ExportFromInputs_export_at
-- name    : GlobalTheory.ExportFromInputs.export_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:34:09.674491+00:00
-- url     : https://prove2.me/theorems/ad78de77-6f2a-52cf-b7ef-5d958d984099
-- title:
--   Export From Inputs: export at
-- statement:
--   The Export From Inputs construction uses the export at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L371-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L371-L450

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest

theorem GlobalTheory.ExportFromInputs.export_at (E : ExpDat Y) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool)
    (S : Finset (Y.Dat i j b)) (h3 : IsotypicPartsInternalDirectSum Y E) (h7 : admT4 Y E)
    (hF : FullRk Y E i j b (SgJ Y E i j b)) (hS : BasisOf Y i j b (SgJ Y E i j b) S)
    (k : ℕ) (Q : Finset (PlE D.host)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (hψ : TwOK i k Q ψ) (hu : UnrG ψ)
    (e : ℝ)
    (H : ∀ T : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b),
      IsLatIn T (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) →
      (ThPsi Y i j b k Q ψ (SgJ Y E i j b)).map ((AO Y i j b).baseChange (X.Ok i k)) ≤ T →
      sIdx (X.l i) ((Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) T ≤
        sIdx (X.l i) (Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i))
          ((Th Y i j b (SgJ Y E i j b)).map (AO Y i j b)) + e) :
    IdxAt Y i j b (SgJ Y E i j b) k Q ψ e ∧
      IsLatIn (eThPsi Y i j b k Q ψ (SgJ Y E i j b)) (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) ∧
      InclAt Y i j b (SgJ Y E i j b) k Q ψ := by sorry
