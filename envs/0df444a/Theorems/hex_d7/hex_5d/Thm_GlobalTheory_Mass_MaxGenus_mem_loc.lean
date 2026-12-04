-- Prove2me | Theorems.hex_d7.hex_5d.Thm_GlobalTheory_Mass_MaxGenus_mem_loc
-- name    : GlobalTheory.Mass.MaxGenus.mem_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:44:26.972717+00:00
-- url     : https://prove2.me/theorems/d75d964d-b385-5fe8-aa88-97ee35a1bec4
-- title:
--   Max Genus: mem loc
-- statement:
--   The Max Genus construction uses the mem loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemGenusIffMaximalIntegralHermitianLattice.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemGenusIffMaximalIntegralHermitianLattice.lean#L139-L142

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_b1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemHcompl
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodulaStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_e7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminanStatement
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlaceStatement
import Definitions.hex_8f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeBadPrimesIffGramDetStatement
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemGenusIffMaximalIntegralHermitianLattice
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.MaxGenus
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.Mass.MaxGenus.mem_loc {W : Type} [AddCommGroup W] [Module (𝓞 K) W] {p : HeightOneSpectrum (𝓞 K)}
    (hc : conjIdeal (K := K) p.asIdeal = p.asIdeal) (L : Submodule (𝓞 K) W) (v : W) :
    v ∈ loc (K := K) p.asIdeal L ↔ ∃ s, s ∉ p.asIdeal ∧ s • v ∈ L := by sorry
