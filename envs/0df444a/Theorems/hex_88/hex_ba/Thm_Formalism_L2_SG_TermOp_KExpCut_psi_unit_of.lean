-- Prove2me | Theorems.hex_88.hex_ba.Thm_Formalism_L2_SG_TermOp_KExpCut_psi_unit_of
-- name    : Formalism.L2.SG.TermOp.KExpCut.psi_unit_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:24.449313+00:00
-- url     : https://prove2.me/theorems/88ba2410-fb4c-53d3-a626-063537728a07
-- title:
--   KExp Cut: psi unit of
-- statement:
--   The KExp Cut construction uses the psi unit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L235-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L235-L250

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem Formalism.L2.SG.TermOp.KExpCut.psi_unit_of {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ψ : E ⊗[F] Formalism.MainNotions.S.Af F → ℂ) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    (hint : ∀ x ∈ Formalism.MainNotions.S.IntAf F E, ψ x = 1) (x : E ⊗[F] Formalism.MainNotions.S.Af F) : ‖ψ x‖ = 1 := by sorry
