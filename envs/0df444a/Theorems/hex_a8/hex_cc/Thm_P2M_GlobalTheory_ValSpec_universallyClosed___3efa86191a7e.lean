-- Prove2me | Theorems.hex_a8.hex_cc.Thm_P2M_GlobalTheory_ValSpec_universallyClosed___3efa86191a7e
-- name    : P2M_GlobalTheory_ValSpec_universallyClosed___3efa86191a7e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:11:50.730101+00:00
-- url     : https://prove2.me/theorems/a8cc272f-8b30-5a67-b17e-ff03aec8d4c9
-- title:
--   P2 M Global Theory Val Spec universally Closed   3efa86191a7e: P2 M Global Theory Val Spec universally Closed   3efa86191a7e
-- statement:
--   The P2 M Global Theory Val Spec universally Closed   3efa86191a7e construction uses the P2 M Global Theory Val Spec universally Closed   3efa86191a7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTrdegValuationBound.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTrdegValuationBound.lean#L26-L32

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTrdegValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ValSpec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem P2M_GlobalTheory_ValSpec_universallyClosed___3efa86191a7e (Z : Mdl Y i₀) : UniversallyClosed Z.π := by sorry

alias «GlobalTheory».«ValSpec».«universallyClosed_π» := P2M_GlobalTheory_ValSpec_universallyClosed___3efa86191a7e
