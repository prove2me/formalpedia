-- Prove2me | Theorems.hex_4b.hex_e2.Thm_GlobalTheory_CompAdds_normOn_eq_of_mass
-- name    : GlobalTheory.CompAdds.normOn_eq_of_mass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:41:10.651494+00:00
-- url     : https://prove2.me/theorems/4be24693-0cef-5acf-9149-4bcaef5b36d0
-- title:
--   Comp Adds: norm On eq of mass
-- statement:
--   The Comp Adds construction uses the norm On eq of mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComponentRanksDegreesAddWithMasses.lean#L156-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComponentRanksDegreesAddWithMasses.lean#L156-L165

import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemOfMemSpan
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerRealizeEqZero
import Definitions.hex_8c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGramComp
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegScale
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRanksDegreesAddWithMasses
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompAdds.normOn_eq_of_mass (hO : Orthogonal U V dict G) (Z : Comp Xo c) (σ : c.F →+* ℂ)
    (hm : 0 < mass U V dict Z σ) (f : cuspOn U Z G) :
    normOn U (xiR D) V dict Z G σ f = (Real.sqrt (mass U V dict Z σ))⁻¹ * normRes U V dict Z G σ f := by sorry
