-- Prove2me | Theorems.hex_a7.hex_29.Thm_PositivityTheory_SiegelWeilFormula_Ald_adapted_e
-- name    : PositivityTheory.SiegelWeilFormula.Ald.adapted_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:55:12.062504+00:00
-- url     : https://prove2.me/theorems/a729a68b-039f-5ba2-bf10-6649f3679424
-- title:
--   Ald: adapted e
-- statement:
--   The Ald construction uses the adapted e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L35-L40

import Definitions.hex_63.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartFacts
import Definitions.hex_7d.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_UnitaryConjIff
import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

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

theorem PositivityTheory.SiegelWeilFormula.Ald.adapted_e {m k : ℕ} {bs : Module.Basis (Fin 2) F E} {A : Spc F E m} {Y : Spc F E k} {c : GL (Fin k ⊕ Fin k) E}
    {dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (dbl (incM F Y.J))) (Fin m × Fin k × Fin 2)}
    (hd : IsAdapted bs A Y c dd) (w : Matrix (Fin m) (Fin k ⊕ Fin k) (AE F E)) :
    dd.e w = (crdB bs (frQ c w).toCols₂, fun k => Bf σ A.J (frQ c w).toCols₁ (Ek bs k)) := by sorry
