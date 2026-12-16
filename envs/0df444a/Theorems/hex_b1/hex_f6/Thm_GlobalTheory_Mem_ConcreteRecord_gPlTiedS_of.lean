-- Prove2me | Theorems.hex_b1.hex_f6.Thm_GlobalTheory_Mem_ConcreteRecord_gPlTiedS_of
-- name    : GlobalTheory.Mem.ConcreteRecord.gPlTiedS_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:48.24428+00:00
-- url     : https://prove2.me/theorems/b1f61fbf-26ac-5e8b-b5a2-1bf915cca21c
-- title:
--   Concrete Record: g Pl Tied S of
-- statement:
--   The Concrete Record construction uses the g Pl Tied S of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConcrete.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConcrete.lean#L100-L110

import Mathlib
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsEmbeddingOfRingTie
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_2c.hex_0a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CompanionOfBaseTied
import Definitions.hex_2c.hex_17.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_RecursiveTieLevelZeroEq
import Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdentificationPlaceEqInducedRealPlaceStatement
import Definitions.hex_ef.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcrete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms GlobalTheory.Mem.LocalPack
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ConcreteRecord
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
variable (D : D7) (L0 : LevelData D)

theorem GlobalTheory.Mem.ConcreteRecord.gPlTiedS_of {X : D7} {Gt : GatTies X} (H0 : Formalism.L2.Herm.Herm0 X)
    (hpl : ∀ u w hg (v : Fin (X.gat u w hg).P.nV) (s : Fin ((X.gat u w hg).P.n' v)) (x : 𝓞 X.host.F),
      x ∈ ((H0.g u w hg).pl v).1.asIdeal ↔
        (0 : WithTop ℤ) < X.what₂.places.val w (tauLL X (Gt.gat_pos u w hg ⟨v, s⟩) (algebraMap X.host.F X.host.E (x : X.host.F))))
    (B : Formalism.L2.Herm.HermColsCh X) (gS : Formalism.L2.Herm.SymmetricGroupCompatibility X B) (hB : B.lev0 = H0.lev0) (hg : HEq gS H0.g) :
    Formalism.L2.Herm.SymmetricGroupCompatibleAtPlaces X B gS Gt := by sorry
