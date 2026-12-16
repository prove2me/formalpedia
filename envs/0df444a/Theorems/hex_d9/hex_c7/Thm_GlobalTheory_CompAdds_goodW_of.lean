-- Prove2me | Theorems.hex_d9.hex_c7.Thm_GlobalTheory_CompAdds_goodW_of
-- name    : GlobalTheory.CompAdds.goodW_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:39:47.102499+00:00
-- url     : https://prove2.me/theorems/d9c72abc-b42b-520d-a65a-d31b5e33790a
-- title:
--   Comp Adds: good W of
-- statement:
--   The Comp Adds construction uses the good W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComponentRanksDegreesAddWithMasses.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComponentRanksDegreesAddWithMasses.lean#L136-L154

import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemOfMemSpan
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerRealizeEqZero
import Definitions.hex_8c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGramComp
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegScale
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRanksDegreesAddWithMasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompAdds
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (V : (c.F →+* ℂ) → HSp D)
  (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
variable {U V dict} {G : WTZ D.host.E}

theorem GlobalTheory.CompAdds.goodW_of (hS : Splits U G) (hO : Orthogonal U V dict G) (h : ∀ Z, GoodOn U (xiR D) V dict Z G) :
    GoodW U (xiR D) V dict G := by sorry
