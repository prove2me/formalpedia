-- Prove2me | Theorems.hex_66.hex_95.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_trunc
-- name    : GlobalTheory.Mem.Col2.TypeLev.exists_trunc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:50.823906+00:00
-- url     : https://prove2.me/theorems/6695f3c2-0857-519e-9629-25d615bdbc37
-- title:
--   Type Lev: exists trunc
-- statement:
--   The Type Lev construction uses the exists trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L154-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L154-L171

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (hc)

theorem GlobalTheory.Mem.Col2.TypeLev.exists_trunc (x : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (E ⊗[F] v.adicCompletion F)) (s : Finset (HeightOneSpectrum (𝓞 F)))
    (h1 : ∀ v ∈ s, x v ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F))
    (h2 : ∀ v ∈ s, x v ∈ stabGL (Formalism.L2.Herm.locL v (Formalism.L2.Col.stdLat E n))) :
    ∃ z ∈ St (1 : GL (Fin n) (AfE F E)), z ∈ UAd hc n ∧ (∀ v ∈ s, bc (prV (E := E) v) z = x v) ∧
      ∀ v ∉ s, bc (prV (E := E) v) z = 1 := by sorry
