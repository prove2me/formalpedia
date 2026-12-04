-- Prove2me | Theorems.hex_76.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_norm_comb_le
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.norm_comb_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:26:37.661675+00:00
-- url     : https://prove2.me/theorems/76fc0a61-604e-5c83-9c5c-540605b5be31
-- title:
--   Sw Loc Fin: norm comb le
-- statement:
--   The Sw Loc Fin construction uses the norm comb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/MeasurePreservingOfAddEquiv.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/MeasurePreservingOfAddEquiv.lean#L173-L180

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_c1.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_SmallSub
import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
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
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}
variable {p q : ℕ}
variable {n : ℕ}
variable (v)

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.norm_comb_le {X : Type*} [SeminormedAddCommGroup X] [Module (Fv F v) X] [NormSMulClass (Fv F v) X]
    (a : Fv F v ⊗[F] E) (w : Fin (Module.finrank F E) → X) :
    ‖∑ i, crd v a i • w i‖ ≤ (∑ i, ‖w i‖) * nA v a := by sorry
