-- Prove2me | Theorems.hex_6a.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Ald_Bf_Ek
-- name    : PositivityTheory.SiegelWeilFormula.Ald.Bf_Ek
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:57:32.812194+00:00
-- url     : https://prove2.me/theorems/6a68520d-529e-5c80-8dba-e09e39a9cdfe
-- title:
--   Ald: Bf Ek
-- statement:
--   The Ald construction uses the Bf Ek property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L25-L30

import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
import Definitions.hex_f0.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Ald.Bf_Ek {m k : ℕ} (bs : Module.Basis (Fin 2) F E) (J : Matrix (Fin m) (Fin m) E) (X : Mx F E m k)
    (q : Fin m × Fin k × Fin 2) : Bf σ J X (Ek bs q) =
      Algebra.trace (AF F) (AE F E) ((∑ p, X p q.2.1 * incM F J p q.1) * cA σ ((1 : AF F) ⊗ₜ[F] bs q.2.2)) := by sorry
