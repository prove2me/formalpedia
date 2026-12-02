-- Prove2me | Theorems.hex_92.hex_dc.Thm_Besicovitch_gramCertificates_wLower_6
-- name    : Besicovitch.gramCertificates_wLower_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:03.911733+00:00
-- url     : https://prove2.me/theorems/92dc1a7e-ac0c-5805-ad17-76273bd887b1
-- title:
--   Besicovitch: gram Certificates w Lower 6
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L382-L383
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L382-L383

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_6 :
    (gramCertificates 6).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_6
