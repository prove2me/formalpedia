-- Prove2me | Theorems.hex_53.hex_3e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_stable
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:59:58.089393+00:00
-- url     : https://prove2.me/theorems/533ef9a6-25af-55f9-8abb-b0b95a68eaa3
-- title:
--   Sh Nu: stable
-- statement:
--   The Sh Nu construction uses the stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L16-L34

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.stable (v : HeightOneSpectrum (𝓞 F)) {L : AddSubgroup (Fin n → Fv F v ⊗[F] E)} (hL : IsCO L) :
    ∃ r > 0, ∀ d : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v d ≤ r → ∀ y ∈ L,
      ((1 : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) + d).mulVec y ∈ L := by sorry
