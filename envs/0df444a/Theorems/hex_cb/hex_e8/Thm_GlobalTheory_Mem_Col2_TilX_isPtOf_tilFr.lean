-- Prove2me | Theorems.hex_cb.hex_e8.Thm_GlobalTheory_Mem_Col2_TilX_isPtOf_tilFr
-- name    : GlobalTheory.Mem.Col2.TilX.isPtOf_tilFr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:02:51.43447+00:00
-- url     : https://prove2.me/theorems/cbe81510-ccb2-5ac9-8e64-31bcf1a627f4
-- title:
--   Til X: is Pt Of til Fr
-- statement:
--   The Til X construction uses the is Pt Of til Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L357-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L357-L446

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]

theorem GlobalTheory.Mem.Col2.TilX.isPtOf_tilFr {hc : Formalism.BasicNotions.CMData F E} {N n : ℕ} (hN : N = n + 1) {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
    [IsEmpty Q] {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hpi1 : ∀ w : SG, pi - 1 ∈ w.1.asIdeal)
    {p : DecoF E n ∅ SG Q} {y : GL (Fin n) (AfE F E)} (hy : IsPtOf hc y p)
    {k : GL (Fin N) (AfE F E)} (hku : k ∈ Formalism.L2.Herm.UstdAf hc N) (hkl : Formalism.L2.Herm.Carries k (stdLat E N) (stdLat E N))
    (hkw : ∀ (w : SG) (i j : Fin N), adAt F w.1 ((k⁻¹ : GL (Fin N) (AfE F E)).1 i j) = (1 : Matrix (Fin N) (Fin N) (w.1.adicCompletion E)) i j)
    (hkT : ∀ (P : ST) (r j : Fin N), r.1 + 1 = N → HasRes P.1 (adAt F P.1 ((k⁻¹ : GL (Fin N) (AfE F E)).1 r j))
      (if j = r then Ideal.Quotient.mk P.1.asIdeal (cO E pi) else 0)) :
    IsPtOf hc (extGL hN y * k) (tilFr (ST := ST) hN pi p) := by sorry
