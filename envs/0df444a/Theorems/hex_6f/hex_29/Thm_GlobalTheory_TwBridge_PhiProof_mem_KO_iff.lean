-- Prove2me | Theorems.hex_6f.hex_29.Thm_GlobalTheory_TwBridge_PhiProof_mem_KO_iff
-- name    : GlobalTheory.TwBridge.PhiProof.mem_KO_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:46:22.114723+00:00
-- url     : https://prove2.me/theorems/6f29bc2d-cadc-50b7-b636-31b8af05a3a9
-- title:
--   Phi Proof: mem KO iff
-- statement:
--   The Phi Proof construction uses the mem KO iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricTestFunctionsAgreeRationalPoints.lean#L50-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricTestFunctionsAgreeRationalPoints.lean#L50-L89

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TwBridge.PhiProof.mem_KO_iff (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ) (hC : IsCompl P q ι ϖ)
    (hU : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (κ l : ℕ) (M : ℕ → ℕ → E) :
    (∃ g ∈ KO k (Fin κ ⊕ Fin l), g.val = Matrix.of fun a b => ι (M (lPos a) (lPos b))) ↔
      (∀ p p', p < κ + l → p' < κ + l → IntAt P (M p p')) ∧
        IsUnit (redP P (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1))) := by sorry
