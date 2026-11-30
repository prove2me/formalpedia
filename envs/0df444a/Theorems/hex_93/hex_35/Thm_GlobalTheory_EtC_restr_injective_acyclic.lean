-- Prove2me | Theorems.hex_93.hex_35.Thm_GlobalTheory_EtC_restr_injective_acyclic
-- name    : GlobalTheory.EtC.restr_injective_acyclic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:36.393152+00:00
-- url     : https://prove2.me/theorems/9335f4ea-9aff-5e11-8661-3c7d88b03147
-- title:
--   Et C: restr injective acyclic
-- statement:
--   The Et C construction uses the restr injective acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsInjectiveSheafAcyclic.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsInjectiveSheafAcyclic.lean#L15-L28

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_c9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijectiveStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_67.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonEtaleHypercohomologyOfRetractStatement
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafRetractOfCoinducedStatement
import Definitions.hex_47.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjectiveStatement
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolutionStatement
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExactStatement
import Definitions.hex_f9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem GlobalTheory.EtC.restr_injective_acyclic : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (I : Shv S) [Injective I]
    (P : PSh) (n : ℤ), 0 < n → Subsingleton (H R (disc.obj P) ((restr φ).obj I) n) := by sorry
