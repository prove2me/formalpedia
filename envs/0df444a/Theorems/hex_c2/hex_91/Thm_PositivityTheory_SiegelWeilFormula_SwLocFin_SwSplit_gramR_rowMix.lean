-- Prove2me | Theorems.hex_c2.hex_91.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_gramR_rowMix
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.gramR_rowMix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:01:46.410525+00:00
-- url     : https://prove2.me/theorems/c291a745-218d-5300-9c15-665ab9b5dc4f
-- title:
--   Sw Split: gram R row Mix
-- statement:
--   The Sw Split construction uses the gram R row Mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L69-L78

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.gramR_rowMix (hcm : IsCMExt F E σ) (J : Matrix (Fin M) (Fin M) E) (a : Matrix (Fin n) (Fin n) (R ⊗[F] E))
    (Y : Fin n → Fin M → R ⊗[F] E) :
    gramR R σ J (rowMix (a.map (sigR R σ)) Y) = a * gramR R σ J Y * (a.map (sigR R σ))ᵀ := by sorry
